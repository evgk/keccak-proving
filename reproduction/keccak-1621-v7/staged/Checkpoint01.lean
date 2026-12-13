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
record_rows 512 width 128
join_columns 512
record_rows 640 width 128
join_columns 640
record_rows 768 width 128
join_columns 768
record_rows 896 width 128
join_columns 896
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part1 : Good 4 4 (combine 2 (combine 1 (fun _ => Dense.columns512) (fun _ => Dense.columns640)) (combine 1 (fun _ => Dense.columns768) (fun _ => Dense.columns896))) :=
  (@glue 4 2 _ _ (@glue 4 1 _ _ (@fromBlock 4 _ _ Dense.cert512 Dense.checked512) (@fromBlock 5 _ _ Dense.cert640 Dense.checked640)) (@glue 6 1 _ _ (@fromBlock 6 _ _ Dense.cert768 Dense.checked768) (@fromBlock 7 _ _ Dense.cert896 Dense.checked896)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
