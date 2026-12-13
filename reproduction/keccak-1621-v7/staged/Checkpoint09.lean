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
record_rows 4608 width 128
join_columns 4608
record_rows 4736 width 128
join_columns 4736
record_rows 4864 width 128
join_columns 4864
record_rows 4992 width 128
join_columns 4992
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part9 : Good 36 4 (combine 2 (combine 1 (fun _ => Dense.columns4608) (fun _ => Dense.columns4736)) (combine 1 (fun _ => Dense.columns4864) (fun _ => Dense.columns4992))) :=
  (@glue 36 2 _ _ (@glue 36 1 _ _ (@fromBlock 36 _ _ Dense.cert4608 Dense.checked4608) (@fromBlock 37 _ _ Dense.cert4736 Dense.checked4736)) (@glue 38 1 _ _ (@fromBlock 38 _ _ Dense.cert4864 Dense.checked4864) (@fromBlock 39 _ _ Dense.cert4992 Dense.checked4992)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
