import Juggler.Descent

namespace Juggler.Block376

private theorem checked1 : oddBlock 11 3080193 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3082241 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3084289 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3086337 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3080193 ≤ i) (hi : i < 3088385) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3084289
  ·
    by_cases cut1_2 : i < 3082241
    ·
      exact oddBlockSound 11 3080193 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3082241 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3086337
    ·
      exact oddBlockSound 11 3084289 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3086337 checked4 i (by omega) (by omega)

end Juggler.Block376
