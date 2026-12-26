import Juggler.Descent

namespace Juggler.Block356

private theorem checked1 : oddBlock 11 2916353 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2918401 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2920449 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2922497 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2916353 ≤ i) (hi : i < 2924545) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2920449
  ·
    by_cases cut1_2 : i < 2918401
    ·
      exact oddBlockSound 11 2916353 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2918401 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2922497
    ·
      exact oddBlockSound 11 2920449 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2922497 checked4 i (by omega) (by omega)

end Juggler.Block356
