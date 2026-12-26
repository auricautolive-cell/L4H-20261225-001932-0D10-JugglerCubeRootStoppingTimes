import Juggler.Descent

namespace Juggler.Block065

private theorem checked1 : oddBlock 11 532481 = true := by decide +kernel
private theorem checked2 : oddBlock 11 534529 = true := by decide +kernel
private theorem checked3 : oddBlock 11 536577 = true := by decide +kernel
private theorem checked4 : oddBlock 11 538625 = true := by decide +kernel

theorem covered (i : Nat) (lo : 532481 ≤ i) (hi : i < 540673) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 536577
  ·
    by_cases cut1_2 : i < 534529
    ·
      exact oddBlockSound 11 532481 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 534529 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 538625
    ·
      exact oddBlockSound 11 536577 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 538625 checked4 i (by omega) (by omega)

end Juggler.Block065
