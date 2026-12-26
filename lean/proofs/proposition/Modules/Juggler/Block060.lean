import Juggler.Descent

namespace Juggler.Block060

private theorem checked1 : oddBlock 11 491521 = true := by decide +kernel
private theorem checked2 : oddBlock 11 493569 = true := by decide +kernel
private theorem checked3 : oddBlock 11 495617 = true := by decide +kernel
private theorem checked4 : oddBlock 11 497665 = true := by decide +kernel

theorem covered (i : Nat) (lo : 491521 ≤ i) (hi : i < 499713) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 495617
  ·
    by_cases cut1_2 : i < 493569
    ·
      exact oddBlockSound 11 491521 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 493569 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 497665
    ·
      exact oddBlockSound 11 495617 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 497665 checked4 i (by omega) (by omega)

end Juggler.Block060
