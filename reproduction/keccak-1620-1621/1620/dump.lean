-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
-- Read the selected supports and actual column witnesses from a compiled bundle.
-- No data from this file are used in the proof.
import Candidate

open B_7d4966f8c20dce896f924957b4b8db82f15254e208fa1051c599af5222358827

def appendLE (dest : ByteArray) (n bytes : Nat) : ByteArray := Id.run do
  let mut out := dest
  for i in [:bytes] do
    out := out.push ((n >>> (i*8)) &&& 255).toUInt8
  return out

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected one output path")
  let mut output := ByteArray.empty
  let columns := (Array.range 1600).map Window.sample
  for j in [:1920] do
    let address := Window.address (Window.headPos j)
    let mut row := 0
    for i in [:1600] do
      if (columns[i]?.getD 0).testBit j then row := row ||| (1 <<< i)
    unless Window.row j == row do throw (IO.userError s!"Mismatch at row {j}")
    output := appendLE (appendLE output address 4) row 200
  IO.FS.writeBinFile path output
  IO.println s!"Wrote {output.size} bytes"
