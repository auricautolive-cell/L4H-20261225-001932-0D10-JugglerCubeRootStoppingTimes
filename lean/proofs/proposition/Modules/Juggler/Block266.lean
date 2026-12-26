import Juggler.Descent

namespace Juggler.Block266

private theorem checked1 : oddBlock 11 2179073 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2181121 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2183169 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2185217 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2179073 ≤ i) (hi : i < 2187265) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2183169
  ·
    by_cases cut1_2 : i < 2181121
    ·
      exact oddBlockSound 11 2179073 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2181121 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2185217
    ·
      exact oddBlockSound 11 2183169 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2185217 checked4 i (by omega) (by omega)

end Juggler.Block266
