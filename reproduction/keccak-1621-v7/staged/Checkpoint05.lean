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
record_rows 2560 width 128
join_columns 2560
record_rows 2688 width 128
join_columns 2688
record_rows 2816 width 128
join_columns 2816
record_rows 2944 width 128
join_columns 2944
end Dense
end
namespace SplitStudy
open Slabs ParallelStream
theorem part5 : Good 20 4 (combine 2 (combine 1 (fun _ => Dense.columns2560) (fun _ => Dense.columns2688)) (combine 1 (fun _ => Dense.columns2816) (fun _ => Dense.columns2944))) :=
  (@glue 20 2 _ _ (@glue 20 1 _ _ (@fromBlock 20 _ _ Dense.cert2560 Dense.checked2560) (@fromBlock 21 _ _ Dense.cert2688 Dense.checked2688)) (@glue 22 1 _ _ (@fromBlock 22 _ _ Dense.cert2816 Dense.checked2816) (@fromBlock 23 _ _ Dense.cert2944 Dense.checked2944)))
end SplitStudy

end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
