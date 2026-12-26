import Juggler.Descent

namespace Juggler.Block221

private theorem checked1 : oddBlock 11 1810433 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1812481 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1814529 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1816577 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1810433 ≤ i) (hi : i < 1818625) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1814529
  ·
    by_cases cut1_2 : i < 1812481
    ·
      exact oddBlockSound 11 1810433 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1812481 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1816577
    ·
      exact oddBlockSound 11 1814529 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1816577 checked4 i (by omega) (by omega)

end Juggler.Block221
