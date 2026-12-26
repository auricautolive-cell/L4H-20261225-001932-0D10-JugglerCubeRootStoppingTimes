import Juggler.Descent

namespace Juggler.Block182

private theorem checked1 : oddBlock 11 1490945 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1492993 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1495041 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1497089 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1490945 ≤ i) (hi : i < 1499137) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1495041
  ·
    by_cases cut1_2 : i < 1492993
    ·
      exact oddBlockSound 11 1490945 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1492993 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1497089
    ·
      exact oddBlockSound 11 1495041 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1497089 checked4 i (by omega) (by omega)

end Juggler.Block182
