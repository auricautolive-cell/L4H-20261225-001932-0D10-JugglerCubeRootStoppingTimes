import Juggler.Descent

namespace Juggler.Block085

private theorem checked1 : oddBlock 11 696321 = true := by decide +kernel
private theorem checked2 : oddBlock 11 698369 = true := by decide +kernel
private theorem checked3 : oddBlock 11 700417 = true := by decide +kernel
private theorem checked4 : oddBlock 11 702465 = true := by decide +kernel

theorem covered (i : Nat) (lo : 696321 ≤ i) (hi : i < 704513) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 700417
  ·
    by_cases cut1_2 : i < 698369
    ·
      exact oddBlockSound 11 696321 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 698369 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 702465
    ·
      exact oddBlockSound 11 700417 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 702465 checked4 i (by omega) (by omega)

end Juggler.Block085
