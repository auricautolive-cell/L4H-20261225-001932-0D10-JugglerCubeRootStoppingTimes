import Juggler.Descent

namespace Juggler.Block402

private theorem checked1 : oddBlock 11 3293185 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3295233 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3297281 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3299329 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3293185 ≤ i) (hi : i < 3301377) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3297281
  ·
    by_cases cut1_2 : i < 3295233
    ·
      exact oddBlockSound 11 3293185 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3295233 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3299329
    ·
      exact oddBlockSound 11 3297281 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3299329 checked4 i (by omega) (by omega)

end Juggler.Block402
