import Juggler.Descent

namespace Juggler.Block295

private theorem checked1 : oddBlock 11 2416641 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2418689 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2420737 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2422785 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2416641 ≤ i) (hi : i < 2424833) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2420737
  ·
    by_cases cut1_2 : i < 2418689
    ·
      exact oddBlockSound 11 2416641 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2418689 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2422785
    ·
      exact oddBlockSound 11 2420737 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2422785 checked4 i (by omega) (by omega)

end Juggler.Block295
