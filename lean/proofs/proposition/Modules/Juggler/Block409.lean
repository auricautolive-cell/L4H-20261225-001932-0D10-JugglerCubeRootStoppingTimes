import Juggler.Descent

namespace Juggler.Block409

private theorem checked1 : oddBlock 11 3350529 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3352577 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3354625 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3356673 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3350529 ≤ i) (hi : i < 3358721) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3354625
  ·
    by_cases cut1_2 : i < 3352577
    ·
      exact oddBlockSound 11 3350529 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3352577 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3356673
    ·
      exact oddBlockSound 11 3354625 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3356673 checked4 i (by omega) (by omega)

end Juggler.Block409
