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
record_rows 4096 width 128
join_columns 4096
record_rows 4224 width 128
join_columns 4224
record_rows 4352 width 128
join_columns 4352
record_rows 4480 width 128
join_columns 4480
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part8 : Good 32 4 (combine 2 (combine 1 (fun _ => Dense.columns4096) (fun _ => Dense.columns4224)) (combine 1 (fun _ => Dense.columns4352) (fun _ => Dense.columns4480))) :=
  (@glue 32 2 _ _ (@glue 32 1 _ _ (@fromBlock 32 _ _ Dense.cert4096 Dense.checked4096) (@fromBlock 33 _ _ Dense.cert4224 Dense.checked4224)) (@glue 34 1 _ _ (@fromBlock 34 _ _ Dense.cert4352 Dense.checked4352) (@fromBlock 35 _ _ Dense.cert4480 Dense.checked4480)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
