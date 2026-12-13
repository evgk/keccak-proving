-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
-- Read the selected supports and actual column witnesses from a compiled bundle.
-- No data from this file are used in the proof.
import Candidate

open B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979

def appendLE (dest : ByteArray) (n bytes : Nat) : ByteArray := Id.run do
  let mut out := dest
  for i in [:bytes] do
    out := out.push ((n >>> (i*8)) &&& 255).toUInt8
  return out

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected one output path")
  let mut output := ByteArray.empty
  let columns := (Array.range 1600).map Window.sample
  for j in [:1600] do
    let address := Window.address (Window.headPos j)
    let mut row := 0
    for i in [:1600] do
      if (columns[i]?.getD 0).testBit j then row := row ||| (1 <<< i)
    output := appendLE (appendLE output address 4) row 200
  IO.FS.writeBinFile path output
  IO.println s!"Wrote {output.size} bytes"
