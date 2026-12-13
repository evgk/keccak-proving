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
record_rows 0 width 128
join_columns 0
record_rows 128 width 128
join_columns 128
record_rows 256 width 128
join_columns 256
record_rows 384 width 128
join_columns 384
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part0 : Good 0 4 (combine 2 (combine 1 (fun _ => Dense.columns0) (fun _ => Dense.columns128)) (combine 1 (fun _ => Dense.columns256) (fun _ => Dense.columns384))) :=
  (@glue 0 2 _ _ (@glue 0 1 _ _ (@fromBlock 0 _ _ Dense.cert0 Dense.checked0) (@fromBlock 1 _ _ Dense.cert128 Dense.checked128)) (@glue 2 1 _ _ (@fromBlock 2 _ _ Dense.cert256 Dense.checked256) (@fromBlock 3 _ _ Dense.cert384 Dense.checked384)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
