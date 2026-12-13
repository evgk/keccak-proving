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
record_rows 5120 width 128
join_columns 5120
record_rows 5248 width 128
join_columns 5248
record_rows 5376 width 128
join_columns 5376
record_rows 5504 width 128
join_columns 5504
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part10 : Good 40 4 (combine 2 (combine 1 (fun _ => Dense.columns5120) (fun _ => Dense.columns5248)) (combine 1 (fun _ => Dense.columns5376) (fun _ => Dense.columns5504))) :=
  (@glue 40 2 _ _ (@glue 40 1 _ _ (@fromBlock 40 _ _ Dense.cert5120 Dense.checked5120) (@fromBlock 41 _ _ Dense.cert5248 Dense.checked5248)) (@glue 42 1 _ _ (@fromBlock 42 _ _ Dense.cert5376 Dense.checked5376) (@fromBlock 43 _ _ Dense.cert5504 Dense.checked5504)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
