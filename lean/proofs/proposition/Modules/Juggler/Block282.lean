import Juggler.Descent

namespace Juggler.Block282

private theorem checked1 : oddBlock 11 2310145 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2312193 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2314241 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2316289 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2310145 ≤ i) (hi : i < 2318337) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2314241
  ·
    by_cases cut1_2 : i < 2312193
    ·
      exact oddBlockSound 11 2310145 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2312193 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2316289
    ·
      exact oddBlockSound 11 2314241 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2316289 checked4 i (by omega) (by omega)

end Juggler.Block282
