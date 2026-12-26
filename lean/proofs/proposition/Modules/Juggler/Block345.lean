import Juggler.Descent

namespace Juggler.Block345

private theorem checked1 : oddBlock 11 2826241 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2828289 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2830337 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2832385 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2826241 ≤ i) (hi : i < 2834433) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2830337
  ·
    by_cases cut1_2 : i < 2828289
    ·
      exact oddBlockSound 11 2826241 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2828289 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2832385
    ·
      exact oddBlockSound 11 2830337 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2832385 checked4 i (by omega) (by omega)

end Juggler.Block345
