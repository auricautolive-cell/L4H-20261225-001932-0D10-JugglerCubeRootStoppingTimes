import Juggler.Descent

namespace Juggler.Block292

private theorem checked1 : oddBlock 11 2392065 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2394113 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2396161 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2398209 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2392065 ≤ i) (hi : i < 2400257) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2396161
  ·
    by_cases cut1_2 : i < 2394113
    ·
      exact oddBlockSound 11 2392065 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2394113 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2398209
    ·
      exact oddBlockSound 11 2396161 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2398209 checked4 i (by omega) (by omega)

end Juggler.Block292
