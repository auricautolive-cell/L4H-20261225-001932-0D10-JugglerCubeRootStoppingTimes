import Juggler.Descent

namespace Juggler.Block175

private theorem checked1 : oddBlock 11 1433601 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1435649 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1437697 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1439745 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1433601 ≤ i) (hi : i < 1441793) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1437697
  ·
    by_cases cut1_2 : i < 1435649
    ·
      exact oddBlockSound 11 1433601 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1435649 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1439745
    ·
      exact oddBlockSound 11 1437697 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1439745 checked4 i (by omega) (by omega)

end Juggler.Block175
