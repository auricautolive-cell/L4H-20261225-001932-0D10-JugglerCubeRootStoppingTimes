import Juggler.Descent

namespace Juggler.Block429

private theorem checked1 : oddBlock 11 3514369 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3516417 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3518465 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3520513 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3514369 ≤ i) (hi : i < 3522561) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3518465
  ·
    by_cases cut1_2 : i < 3516417
    ·
      exact oddBlockSound 11 3514369 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3516417 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3520513
    ·
      exact oddBlockSound 11 3518465 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3520513 checked4 i (by omega) (by omega)

end Juggler.Block429
