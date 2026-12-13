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
record_rows 3584 width 128
join_columns 3584
record_rows 3712 width 128
join_columns 3712
record_rows 3840 width 128
join_columns 3840
record_rows 3968 width 128
join_columns 3968
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part7 : Good 28 4 (combine 2 (combine 1 (fun _ => Dense.columns3584) (fun _ => Dense.columns3712)) (combine 1 (fun _ => Dense.columns3840) (fun _ => Dense.columns3968))) :=
  (@glue 28 2 _ _ (@glue 28 1 _ _ (@fromBlock 28 _ _ Dense.cert3584 Dense.checked3584) (@fromBlock 29 _ _ Dense.cert3712 Dense.checked3712)) (@glue 30 1 _ _ (@fromBlock 30 _ _ Dense.cert3840 Dense.checked3840) (@fromBlock 31 _ _ Dense.cert3968 Dense.checked3968)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
