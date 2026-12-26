import Juggler.Descent

namespace Juggler.Block261

private theorem checked1 : oddBlock 11 2138113 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2140161 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2142209 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2144257 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2138113 ≤ i) (hi : i < 2146305) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2142209
  ·
    by_cases cut1_2 : i < 2140161
    ·
      exact oddBlockSound 11 2138113 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2140161 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2144257
    ·
      exact oddBlockSound 11 2142209 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2144257 checked4 i (by omega) (by omega)

end Juggler.Block261
