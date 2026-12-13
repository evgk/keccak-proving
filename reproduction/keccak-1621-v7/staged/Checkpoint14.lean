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
record_rows 7168 width 128
join_columns 7168
record_rows 7296 width 128
join_columns 7296
record_rows 7424 width 128
join_columns 7424
record_rows 7552 width 128
join_columns 7552
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part14 : Good 56 4 (combine 2 (combine 1 (fun _ => Dense.columns7168) (fun _ => Dense.columns7296)) (combine 1 (fun _ => Dense.columns7424) (fun _ => Dense.columns7552))) :=
  (@glue 56 2 _ _ (@glue 56 1 _ _ (@fromBlock 56 _ _ Dense.cert7168 Dense.checked7168) (@fromBlock 57 _ _ Dense.cert7296 Dense.checked7296)) (@glue 58 1 _ _ (@fromBlock 58 _ _ Dense.cert7424 Dense.checked7424) (@fromBlock 59 _ _ Dense.cert7552 Dense.checked7552)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
