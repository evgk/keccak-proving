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
record_rows 6144 width 128
join_columns 6144
record_rows 6272 width 128
join_columns 6272
record_rows 6400 width 128
join_columns 6400
record_rows 6528 width 128
join_columns 6528
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part12 : Good 48 4 (combine 2 (combine 1 (fun _ => Dense.columns6144) (fun _ => Dense.columns6272)) (combine 1 (fun _ => Dense.columns6400) (fun _ => Dense.columns6528))) :=
  (@glue 48 2 _ _ (@glue 48 1 _ _ (@fromBlock 48 _ _ Dense.cert6144 Dense.checked6144) (@fromBlock 49 _ _ Dense.cert6272 Dense.checked6272)) (@glue 50 1 _ _ (@fromBlock 50 _ _ Dense.cert6400 Dense.checked6400) (@fromBlock 51 _ _ Dense.cert6528 Dense.checked6528)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
