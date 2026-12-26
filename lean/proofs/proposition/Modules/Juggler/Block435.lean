import Juggler.Descent

namespace Juggler.Block435

private theorem checked1 : oddBlock 11 3563521 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3565569 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3567617 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3569665 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3563521 ≤ i) (hi : i < 3571713) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3567617
  ·
    by_cases cut1_2 : i < 3565569
    ·
      exact oddBlockSound 11 3563521 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3565569 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3569665
    ·
      exact oddBlockSound 11 3567617 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3569665 checked4 i (by omega) (by omega)

end Juggler.Block435
