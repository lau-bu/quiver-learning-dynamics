import Divergence.Num

/-! Replay the verified integer checker without a network connection.
Run from the Lean project directory with lake env lean --run CheckRows.lean. -/

open Divergence.Num

def main (args : List String) : IO UInt32 := do
  let filename := args.headD "verification/boolq/rows.txt"
  let rows := parse (← IO.FS.readFile filename)
  IO.println s!"Checking {rows.length} fitting rows."
  let ok := check rows
  IO.println s!"check rows = {ok}"
  return if ok then 0 else 1
