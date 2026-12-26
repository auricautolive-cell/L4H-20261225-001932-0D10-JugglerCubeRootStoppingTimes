import Juggler.Descent

namespace Juggler.Block450

private theorem checked1 : oddBlock 11 3686401 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3688449 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3690497 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3692545 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3686401 ≤ i) (hi : i < 3694593) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3690497
  ·
    by_cases cut1_2 : i < 3688449
    ·
      exact oddBlockSound 11 3686401 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3688449 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3692545
    ·
      exact oddBlockSound 11 3690497 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3692545 checked4 i (by omega) (by omega)

end Juggler.Block450
