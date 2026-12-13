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
record_rows 1024 width 128
join_columns 1024
record_rows 1152 width 128
join_columns 1152
record_rows 1280 width 128
join_columns 1280
record_rows 1408 width 128
join_columns 1408
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part2 : Good 8 4 (combine 2 (combine 1 (fun _ => Dense.columns1024) (fun _ => Dense.columns1152)) (combine 1 (fun _ => Dense.columns1280) (fun _ => Dense.columns1408))) :=
  (@glue 8 2 _ _ (@glue 8 1 _ _ (@fromBlock 8 _ _ Dense.cert1024 Dense.checked1024) (@fromBlock 9 _ _ Dense.cert1152 Dense.checked1152)) (@glue 10 1 _ _ (@fromBlock 10 _ _ Dense.cert1280 Dense.checked1280) (@fromBlock 11 _ _ Dense.cert1408 Dense.checked1408)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
