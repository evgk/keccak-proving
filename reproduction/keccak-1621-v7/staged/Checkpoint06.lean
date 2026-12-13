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
record_rows 3072 width 128
join_columns 3072
record_rows 3200 width 128
join_columns 3200
record_rows 3328 width 128
join_columns 3328
record_rows 3456 width 128
join_columns 3456
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part6 : Good 24 4 (combine 2 (combine 1 (fun _ => Dense.columns3072) (fun _ => Dense.columns3200)) (combine 1 (fun _ => Dense.columns3328) (fun _ => Dense.columns3456))) :=
  (@glue 24 2 _ _ (@glue 24 1 _ _ (@fromBlock 24 _ _ Dense.cert3072 Dense.checked3072) (@fromBlock 25 _ _ Dense.cert3200 Dense.checked3200)) (@glue 26 1 _ _ (@fromBlock 26 _ _ Dense.cert3328 Dense.checked3328) (@fromBlock 27 _ _ Dense.cert3456 Dense.checked3456)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
