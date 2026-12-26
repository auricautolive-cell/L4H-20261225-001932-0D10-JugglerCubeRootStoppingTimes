import Juggler.Descent

namespace Juggler.Block451

private theorem checked1 : oddBlock 11 3694593 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3696641 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3698689 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3700737 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3694593 ≤ i) (hi : i < 3702785) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3698689
  ·
    by_cases cut1_2 : i < 3696641
    ·
      exact oddBlockSound 11 3694593 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3696641 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3700737
    ·
      exact oddBlockSound 11 3698689 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3700737 checked4 i (by omega) (by omega)

end Juggler.Block451
