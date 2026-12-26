import Juggler.Descent

namespace Juggler.Block466

private theorem checked1 : oddBlock 11 3817473 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3819521 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3821569 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3823617 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3817473 ≤ i) (hi : i < 3825665) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3821569
  ·
    by_cases cut1_2 : i < 3819521
    ·
      exact oddBlockSound 11 3817473 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3819521 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3823617
    ·
      exact oddBlockSound 11 3821569 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3823617 checked4 i (by omega) (by omega)

end Juggler.Block466
