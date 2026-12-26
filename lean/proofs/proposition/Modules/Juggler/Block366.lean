import Juggler.Descent

namespace Juggler.Block366

private theorem checked1 : oddBlock 11 2998273 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3000321 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3002369 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3004417 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2998273 ≤ i) (hi : i < 3006465) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3002369
  ·
    by_cases cut1_2 : i < 3000321
    ·
      exact oddBlockSound 11 2998273 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3000321 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3004417
    ·
      exact oddBlockSound 11 3002369 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3004417 checked4 i (by omega) (by omega)

end Juggler.Block366
