import Juggler.Descent

namespace Juggler.Block176

private theorem checked1 : oddBlock 11 1441793 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1443841 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1445889 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1447937 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1441793 ≤ i) (hi : i < 1449985) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1445889
  ·
    by_cases cut1_2 : i < 1443841
    ·
      exact oddBlockSound 11 1441793 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1443841 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1447937
    ·
      exact oddBlockSound 11 1445889 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1447937 checked4 i (by omega) (by omega)

end Juggler.Block176
