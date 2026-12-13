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
record_rows 7680 width 128
join_columns 7680
record_rows 7808 width 128
join_columns 7808
record_rows 7936 width 128
join_columns 7936
record_rows 8064 width 128
join_columns 8064
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part15 : Good 60 4 (combine 2 (combine 1 (fun _ => Dense.columns7680) (fun _ => Dense.columns7808)) (combine 1 (fun _ => Dense.columns7936) (fun _ => Dense.columns8064))) :=
  (@glue 60 2 _ _ (@glue 60 1 _ _ (@fromBlock 60 _ _ Dense.cert7680 Dense.checked7680) (@fromBlock 61 _ _ Dense.cert7808 Dense.checked7808)) (@glue 62 1 _ _ (@fromBlock 62 _ _ Dense.cert7936 Dense.checked7936) (@fromBlock 63 _ _ Dense.cert8064 Dense.checked8064)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
