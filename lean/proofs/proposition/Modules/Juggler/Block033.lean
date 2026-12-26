import Juggler.Descent

namespace Juggler.Block033

private theorem checked1 : oddBlock 11 270337 = true := by decide +kernel
private theorem checked2 : oddBlock 11 272385 = true := by decide +kernel
private theorem checked3 : oddBlock 11 274433 = true := by decide +kernel
private theorem checked4 : oddBlock 11 276481 = true := by decide +kernel

theorem covered (i : Nat) (lo : 270337 ≤ i) (hi : i < 278529) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 274433
  ·
    by_cases cut1_2 : i < 272385
    ·
      exact oddBlockSound 11 270337 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 272385 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 276481
    ·
      exact oddBlockSound 11 274433 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 276481 checked4 i (by omega) (by omega)

end Juggler.Block033
