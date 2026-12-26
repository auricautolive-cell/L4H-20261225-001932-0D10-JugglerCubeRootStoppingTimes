import Juggler.Descent

namespace Juggler.Block163

private theorem checked1 : oddBlock 11 1335297 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1337345 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1339393 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1341441 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1335297 ≤ i) (hi : i < 1343489) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1339393
  ·
    by_cases cut1_2 : i < 1337345
    ·
      exact oddBlockSound 11 1335297 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1337345 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1341441
    ·
      exact oddBlockSound 11 1339393 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1341441 checked4 i (by omega) (by omega)

end Juggler.Block163
