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
record_rows 5632 width 128
join_columns 5632
record_rows 5760 width 128
join_columns 5760
record_rows 5888 width 128
join_columns 5888
record_rows 6016 width 128
join_columns 6016
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part11 : Good 44 4 (combine 2 (combine 1 (fun _ => Dense.columns5632) (fun _ => Dense.columns5760)) (combine 1 (fun _ => Dense.columns5888) (fun _ => Dense.columns6016))) :=
  (@glue 44 2 _ _ (@glue 44 1 _ _ (@fromBlock 44 _ _ Dense.cert5632 Dense.checked5632) (@fromBlock 45 _ _ Dense.cert5760 Dense.checked5760)) (@glue 46 1 _ _ (@fromBlock 46 _ _ Dense.cert5888 Dense.checked5888) (@fromBlock 47 _ _ Dense.cert6016 Dense.checked6016)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
