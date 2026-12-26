import Juggler.Descent

namespace Juggler.Block251

private theorem checked1 : oddBlock 11 2056193 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2058241 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2060289 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2062337 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2056193 ≤ i) (hi : i < 2064385) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2060289
  ·
    by_cases cut1_2 : i < 2058241
    ·
      exact oddBlockSound 11 2056193 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2058241 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2062337
    ·
      exact oddBlockSound 11 2060289 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2062337 checked4 i (by omega) (by omega)

end Juggler.Block251
