import Juggler.Descent

namespace Juggler.Block363

private theorem checked1 : oddBlock 11 2973697 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2975745 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2977793 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2979841 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2973697 ≤ i) (hi : i < 2981889) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2977793
  ·
    by_cases cut1_2 : i < 2975745
    ·
      exact oddBlockSound 11 2973697 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2975745 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2979841
    ·
      exact oddBlockSound 11 2977793 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2979841 checked4 i (by omega) (by omega)

end Juggler.Block363
