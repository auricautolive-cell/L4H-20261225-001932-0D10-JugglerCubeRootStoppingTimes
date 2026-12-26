import Juggler.Descent

namespace Juggler.Block106

private theorem checked1 : oddBlock 11 868353 = true := by decide +kernel
private theorem checked2 : oddBlock 11 870401 = true := by decide +kernel
private theorem checked3 : oddBlock 11 872449 = true := by decide +kernel
private theorem checked4 : oddBlock 11 874497 = true := by decide +kernel

theorem covered (i : Nat) (lo : 868353 ≤ i) (hi : i < 876545) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 872449
  ·
    by_cases cut1_2 : i < 870401
    ·
      exact oddBlockSound 11 868353 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 870401 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 874497
    ·
      exact oddBlockSound 11 872449 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 874497 checked4 i (by omega) (by omega)

end Juggler.Block106
