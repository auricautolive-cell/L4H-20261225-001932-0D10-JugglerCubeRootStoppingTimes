import Juggler.Descent

namespace Juggler.Block419

private theorem checked1 : oddBlock 11 3432449 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3434497 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3436545 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3438593 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3432449 ≤ i) (hi : i < 3440641) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3436545
  ·
    by_cases cut1_2 : i < 3434497
    ·
      exact oddBlockSound 11 3432449 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3434497 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3438593
    ·
      exact oddBlockSound 11 3436545 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3438593 checked4 i (by omega) (by omega)

end Juggler.Block419
