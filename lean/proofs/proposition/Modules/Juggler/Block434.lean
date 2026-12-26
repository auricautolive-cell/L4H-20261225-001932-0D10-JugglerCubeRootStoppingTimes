import Juggler.Descent

namespace Juggler.Block434

private theorem checked1 : oddBlock 11 3555329 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3557377 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3559425 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3561473 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3555329 ≤ i) (hi : i < 3563521) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3559425
  ·
    by_cases cut1_2 : i < 3557377
    ·
      exact oddBlockSound 11 3555329 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3557377 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3561473
    ·
      exact oddBlockSound 11 3559425 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3561473 checked4 i (by omega) (by omega)

end Juggler.Block434
