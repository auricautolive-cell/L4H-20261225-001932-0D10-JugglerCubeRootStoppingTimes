import Juggler.Descent

namespace Juggler.Block154

private theorem checked1 : oddBlock 11 1261569 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1263617 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1265665 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1267713 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1261569 ≤ i) (hi : i < 1269761) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1265665
  ·
    by_cases cut1_2 : i < 1263617
    ·
      exact oddBlockSound 11 1261569 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1263617 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1267713
    ·
      exact oddBlockSound 11 1265665 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1267713 checked4 i (by omega) (by omega)

end Juggler.Block154
