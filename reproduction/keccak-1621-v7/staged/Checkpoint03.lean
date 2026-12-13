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
record_rows 1536 width 128
join_columns 1536
record_rows 1664 width 128
join_columns 1664
record_rows 1792 width 128
join_columns 1792
record_rows 1920 width 128
join_columns 1920
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part3 : Good 12 4 (combine 2 (combine 1 (fun _ => Dense.columns1536) (fun _ => Dense.columns1664)) (combine 1 (fun _ => Dense.columns1792) (fun _ => Dense.columns1920))) :=
  (@glue 12 2 _ _ (@glue 12 1 _ _ (@fromBlock 12 _ _ Dense.cert1536 Dense.checked1536) (@fromBlock 13 _ _ Dense.cert1664 Dense.checked1664)) (@glue 14 1 _ _ (@fromBlock 14 _ _ Dense.cert1792 Dense.checked1792) (@fromBlock 15 _ _ Dense.cert1920 Dense.checked1920)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
