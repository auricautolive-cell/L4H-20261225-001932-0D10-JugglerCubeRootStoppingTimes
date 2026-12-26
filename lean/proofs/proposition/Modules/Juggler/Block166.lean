import Juggler.Descent

namespace Juggler.Block166

private theorem checked1 : oddBlock 11 1359873 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1361921 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1363969 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1366017 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1359873 ≤ i) (hi : i < 1368065) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1363969
  ·
    by_cases cut1_2 : i < 1361921
    ·
      exact oddBlockSound 11 1359873 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1361921 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1366017
    ·
      exact oddBlockSound 11 1363969 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1366017 checked4 i (by omega) (by omega)

end Juggler.Block166
