"""Check this project's one-field-per-line BibTeX subset and local document links."""
import re
import sys
from pathlib import Path
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
REF = ROOT / 'references'
index = REF / 'references.md'
entries = {}
lines = ['# References · 文献与软件索引', '',
         'Generated from [references.bib](references.bib) and [software.bib](software.bib). '
         'See [scope and corrections](README.md) before using these sources.', '']
for name in ('references', 'software'):
    for item in (REF / (name+'.bib')).read_text(encoding='utf8').strip().split('\n\n'):
        head, *fields, end = item.splitlines()
        kind, key = re.fullmatch(r'@(\w+)\{(\w+),', head).groups()
        assert key not in entries and end == '}', key
        row = {}
        for i, field in enumerate(fields):
            k, v = re.fullmatch(r'  (\w+) = \{(.+)\}'+(',' if i+1<len(fields) else ''), field).groups()
            assert k not in row and v.count('{') == v.count('}'), key
            row[k] = v
        assert row['author'] and row['title'] and row['url'].startswith('https://'), key
        if kind == 'article':
            assert row['journal'] and row['volume'] and row['year'], key
        if 'doi' in row:
            assert row['url'] == 'https://doi.org/'+row['doi'], key
        entries[key] = row
        title = row['title'].replace('{','').replace('}','')
        extra = ', '.join(row[f] for f in ('journal','volume','number','pages','eprint','note') if row.get(f))
        lines.extend([f'## {key}', '', row['author'].strip('{}')+' ('+row.get('year','n.d.')+'). '
                      +f'[{title}]({row["url"]})'+('. '+extra if extra else ''), ''])
expected = '\n'.join(lines)
if '--write' in sys.argv:
    index.write_bytes(expected.encode())
assert index.read_text(encoding='utf8') == expected, 'Refresh with python scripts/check_references.py --write'
for p in (ROOT/'形式化证明/Collatz').glob('*.lean'):
    for group in re.findall(r'-- References \[([^\]]+)\]', p.read_text(encoding='utf8')):
        assert set(group.split()) <= entries.keys(), (p,group)
for folder in (ROOT, REF, ROOT/'报告', ROOT/'论文', ROOT/'形式化证明'):
    for p in folder.glob('*.md'):
        body = p.read_text(encoding='utf8')
        for link in re.findall(r'\]\(([^)]+)\)', body):
            if link.startswith(('https://','http://','#')):
                continue
            name, _, frag = unquote(link).partition('#')
            dest = (p.parent/name).resolve()
            assert dest.is_relative_to(ROOT) and dest.exists(), (p,link)
            if dest == index and frag:
                assert frag in entries, (p,link)
        for theorem, mod in re.findall(r'\[`(\w+)`\]\(\.\./形式化证明/Collatz/(\w+)\.lean\)', body):
            src = (ROOT/'形式化证明/Collatz'/(mod+'.lean')).read_text(encoding='utf8')
            assert re.search(r'\btheorem (?:\w+\.)?'+theorem+r'\b',src), (mod,theorem)
print(f'Checked {len(entries)} bibliographic records, local links and Lean reference keys.')
