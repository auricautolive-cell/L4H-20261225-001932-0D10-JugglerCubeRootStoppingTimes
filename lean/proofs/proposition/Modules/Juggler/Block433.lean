import Juggler.Descent

namespace Juggler.Block433

private theorem checked1 : oddBlock 11 3547137 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3549185 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3551233 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3553281 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3547137 ≤ i) (hi : i < 3555329) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3551233
  ·
    by_cases cut1_2 : i < 3549185
    ·
      exact oddBlockSound 11 3547137 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3549185 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3553281
    ·
      exact oddBlockSound 11 3551233 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3553281 checked4 i (by omega) (by omega)

end Juggler.Block433
