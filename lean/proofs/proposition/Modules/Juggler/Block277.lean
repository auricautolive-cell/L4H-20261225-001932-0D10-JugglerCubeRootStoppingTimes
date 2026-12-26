import Juggler.Descent

namespace Juggler.Block277

private theorem checked1 : oddBlock 11 2269185 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2271233 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2273281 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2275329 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2269185 ≤ i) (hi : i < 2277377) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2273281
  ·
    by_cases cut1_2 : i < 2271233
    ·
      exact oddBlockSound 11 2269185 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2271233 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2275329
    ·
      exact oddBlockSound 11 2273281 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2275329 checked4 i (by omega) (by omega)

end Juggler.Block277
