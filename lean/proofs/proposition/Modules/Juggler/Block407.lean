import Juggler.Descent

namespace Juggler.Block407

private theorem checked1 : oddBlock 11 3334145 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3336193 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3338241 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3340289 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3334145 ≤ i) (hi : i < 3342337) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3338241
  ·
    by_cases cut1_2 : i < 3336193
    ·
      exact oddBlockSound 11 3334145 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3336193 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3340289
    ·
      exact oddBlockSound 11 3338241 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3340289 checked4 i (by omega) (by omega)

end Juggler.Block407
