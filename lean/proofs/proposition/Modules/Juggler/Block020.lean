import Juggler.Descent

namespace Juggler.Block020

private theorem checked1 : oddBlock 11 163841 = true := by decide +kernel
private theorem checked2 : oddBlock 11 165889 = true := by decide +kernel
private theorem checked3 : oddBlock 11 167937 = true := by decide +kernel
private theorem checked4 : oddBlock 11 169985 = true := by decide +kernel

theorem covered (i : Nat) (lo : 163841 ≤ i) (hi : i < 172033) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 167937
  ·
    by_cases cut1_2 : i < 165889
    ·
      exact oddBlockSound 11 163841 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 165889 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 169985
    ·
      exact oddBlockSound 11 167937 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 169985 checked4 i (by omega) (by omega)

end Juggler.Block020
