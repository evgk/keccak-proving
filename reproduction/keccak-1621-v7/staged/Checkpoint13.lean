import CheckpointBase
namespace B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
-- FinalCells
section
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option linter.all false
set_option exponentiation.threshold 16384
namespace Dense
record_rows 6656 width 128
join_columns 6656
record_rows 6784 width 128
join_columns 6784
record_rows 6912 width 128
join_columns 6912
record_rows 7040 width 128
join_columns 7040
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part13 : Good 52 4 (combine 2 (combine 1 (fun _ => Dense.columns6656) (fun _ => Dense.columns6784)) (combine 1 (fun _ => Dense.columns6912) (fun _ => Dense.columns7040))) :=
  (@glue 52 2 _ _ (@glue 52 1 _ _ (@fromBlock 52 _ _ Dense.cert6656 Dense.checked6656) (@fromBlock 53 _ _ Dense.cert6784 Dense.checked6784)) (@glue 54 1 _ _ (@fromBlock 54 _ _ Dense.cert6912 Dense.checked6912) (@fromBlock 55 _ _ Dense.cert7040 Dense.checked7040)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
