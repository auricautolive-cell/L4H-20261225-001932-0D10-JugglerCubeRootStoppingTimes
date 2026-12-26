import Juggler.Descent

namespace Juggler.Block059

private theorem checked1 : oddBlock 11 483329 = true := by decide +kernel
private theorem checked2 : oddBlock 11 485377 = true := by decide +kernel
private theorem checked3 : oddBlock 11 487425 = true := by decide +kernel
private theorem checked4 : oddBlock 11 489473 = true := by decide +kernel

theorem covered (i : Nat) (lo : 483329 ≤ i) (hi : i < 491521) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 487425
  ·
    by_cases cut1_2 : i < 485377
    ·
      exact oddBlockSound 11 483329 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 485377 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 489473
    ·
      exact oddBlockSound 11 487425 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 489473 checked4 i (by omega) (by omega)

end Juggler.Block059
