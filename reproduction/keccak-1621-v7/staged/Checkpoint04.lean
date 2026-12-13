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
record_rows 2048 width 128
join_columns 2048
record_rows 2176 width 128
join_columns 2176
record_rows 2304 width 128
join_columns 2304
record_rows 2432 width 128
join_columns 2432
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part4 : Good 16 4 (combine 2 (combine 1 (fun _ => Dense.columns2048) (fun _ => Dense.columns2176)) (combine 1 (fun _ => Dense.columns2304) (fun _ => Dense.columns2432))) :=
  (@glue 16 2 _ _ (@glue 16 1 _ _ (@fromBlock 16 _ _ Dense.cert2048 Dense.checked2048) (@fromBlock 17 _ _ Dense.cert2176 Dense.checked2176)) (@glue 18 1 _ _ (@fromBlock 18 _ _ Dense.cert2304 Dense.checked2304) (@fromBlock 19 _ _ Dense.cert2432 Dense.checked2432)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
