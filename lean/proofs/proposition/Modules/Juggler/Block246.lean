import Juggler.Descent

namespace Juggler.Block246

private theorem checked1 : oddBlock 11 2015233 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2017281 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2019329 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2021377 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2015233 ≤ i) (hi : i < 2023425) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2019329
  ·
    by_cases cut1_2 : i < 2017281
    ·
      exact oddBlockSound 11 2015233 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2017281 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2021377
    ·
      exact oddBlockSound 11 2019329 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2021377 checked4 i (by omega) (by omega)

end Juggler.Block246
