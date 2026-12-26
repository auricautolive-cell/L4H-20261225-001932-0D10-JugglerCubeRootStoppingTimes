import Juggler.Descent

namespace Juggler.Block327

private theorem checked1 : oddBlock 11 2678785 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2680833 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2682881 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2684929 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2678785 ≤ i) (hi : i < 2686977) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2682881
  ·
    by_cases cut1_2 : i < 2680833
    ·
      exact oddBlockSound 11 2678785 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2680833 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2684929
    ·
      exact oddBlockSound 11 2682881 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2684929 checked4 i (by omega) (by omega)

end Juggler.Block327
