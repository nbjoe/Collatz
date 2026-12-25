import Collatz

open Collatz

/-! 输出逐点记录，供人工检查和 verify.py 与正式 Python 实现比对。 -/

def header := "n\tk\tg\ts\tS\tclass\ta\tx\tR\tb\tc\tz\tstatus"

def row (n : Nat) : String :=
  let head := s!"{n}\t{k n}\t{g n}\t{s n}\t{S n}"
  if n = 1 then head ++ "\t1\t-\t-\t-\t-\t-\t1\tterminal" else
  let initial := if A n then "A" else "D"
  let x := splitPoint n
  let z := endpoint x
  let status := if z = 1 then "hit_one" else "complete"
  head ++ s!"\t{initial}\t{a n}\t{x}\t{R n}\t{b x}\t{c x}\t{z}\t{status}"

def readOdd (arg : String) : IO Nat := do
  match arg.toNat? with
  | some n => if n%2 = 1 then return n
  | none => pure ()
  throw (IO.userError "expected a positive odd integer")

def main (args : List String) : IO Unit := do
  if args == ["--help"] then
    IO.println "collatz [odd ...] | --upto N | --stdin (one odd number per line)"
    return
  IO.println header
  match args with
  | ["--upto", arg] =>
    let some limit := arg.toNat? | throw (IO.userError "expected a natural number")
    for i in [0:(limit+1)/2] do
      IO.println (row (2*i+1))
  | ["--stdin"] =>
    let stdin ← IO.getStdin
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      IO.println (row (← readOdd line.trimAscii.toString))
  | [] => for n in [1,3,5,7,27,43,231,351] do IO.println (row n)
  | xs => for arg in xs do IO.println (row (← readOdd arg))
