---
name: ui-smells
description: Avoid and remove LLM-typical UI slop (decorative eyebrows, fake status badges, purple gradients, card nesting, emoji icons, marketing copy, leaked implementation details). Use when building, restyling, or reviewing any user-facing UI, web page, dashboard, landing page, or app screen, and when writing UI copy.
version: 1.0.0
---

# UI Smells

Source: https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb

## Principle: The Motivated Move

Every visual flourish must orient the user, communicate state, or reduce friction.
Like an unmotivated camera move in film, decoration that does none of these is noise.

Before adding any animation, gradient, border, badge, label, or icon, ask:
does it communicate a state change, or guide attention to a high-priority action?
If no, do not add it.

If an element does not help the user understand what the tool does,
where they are, or what to do next, delete it.

## Why You Emit Slop

Know your defaults so you can override them:

1. **Statistical mean.** Unconstrained, your visual choices converge on the average template page:
   purple gradients, rounded cards, Inter, 3-column feature grids.
2. **Flamboyance bias.** You were rewarded for output that *looks* high-effort at a glance.
   Quiet, functional restraint is the correct choice; flash is not.
3. **Context leakage.** You confuse instructions given to you with what the user needs to read.
   "Make this run client-side" must not become a "100% Client-Side Processing" header.

## Smells

### 1. Monospace eyebrows and tactical furniture
- Smell: tiny uppercase tracked monospace labels above headers or cards:
  `01 — FUNCTION, NOT FORM // ACTIVE`, `// SYSTEM STATUS: OPTIMAL`.
- Fix: remove. `Project Settings` needs no `// 02 — CONFIGURATION MODULE`.
  Monospace only for genuine terminal output, code, or serial numbers.

### 2. Context leakage in copy
- Smell: the UI explains its backend, build, architecture, or the brief:
  - "Built with Hugo. Written from Neovim."
  - "All files processed locally in your browser for privacy." (internal utility)
  - "One campus. One app." (the client brief)
  - "Real services, no mocks." (test descriptions)
  - "Your upload is in the queue." / "Not processed yet." (server state, not the person's)
  - `[Save 3 contacts as known people]` (a DB field `relation: known` turned into a label)
- Fix: read every string as the end user. If they do not care about it, delete it.
  Describe the user's task, never the implementation or your instructions.

### 3. Pulsing badges and fake telemetry
- Smell: pulsing green/blue dots, `ACTIVE`, `VERIFIED`, `LIVE`, `SYNCED`, `SYSTEM READY`
  on things that are static or always in that state.
- Fix: badges only for exceptional or non-default state (`DISCONNECTED`, `ERROR`, `SYNCING (3 left)`).
  Normal, perpetual state gets no badge.
  Animate only for an in-flight background process.

### 4. Purple / aurora monoculture
- Smell: unprompted `#6366f1` / `#8b5cf6` primary, 135deg gradients, blurred gradient blobs,
  glassmorphism backdrop blur.
- Fix: high-contrast neutrals plus one deliberate accent.
  Flat solid color over gradient wherever it works.

### 5. Fingernail cards and card inception
- Smell: notches or pill tabs sticking out of card tops;
  cards in cards in `repeat(auto-fit, minmax(280px, 1fr))` grids;
  `border rounded-xl p-4 shadow-sm` on everything.
- Fix: separate with whitespace, divider rules, and type scale.
  Primary workspace large and asymmetric; secondary details compact.

### 6. Emoji and icon over-decoration
- Smell: emoji prefix on every header, nav link, bullet:
  `🚀 Fast Performance`, `✨ Smart Workflows`, `💡 Pro Tip`.
- Fix: no emoji in controls or headings.
  If an icon is needed, use one consistent single-weight set (Lucide, Phosphor, Heroicons),
  and only where it adds clarity.

### 7. Performative marketing copy
- Smell:
  - Verbs: elevate, supercharge, unleash, streamline, empower, unlock, transform, seamless, intuitive.
  - "It's not just X — it's Y."
  - Login screens with several slogans.
  - A hint beside a button that restates the button.
  - A disabled button labelled with an instruction: `[Select items to import]`.
- Fix: literal, plain copy. Functional nouns and verbs.
  - Bad: "Supercharge your team's velocity with next-generation issue tracking."
    Good: "Assign bugs, track progress, and ship updates."
  - Bad: "Welcome back, Alex! Ready to unleash today's potential?"
    Good: "Projects".
  - Bad: `[Add a reference]` plus a sentence explaining it.
    Good: `[Add a known value]`, no sentence.

### 8. Second-order "tasteful AI"
- Smell: the over-correction: oatmeal/cream background (`#FBF9F5`),
  editorial serif (Fraunces, Playfair, Cormorant) plus JetBrains Mono,
  terracotta/clay/sage accents, `//` on headings.
- Fix: this is also a statistical default. Derive the design language from the domain and medium;
  an inventory tracker should not look like an apothecary catalogue.

## Workflow

Building: decide hierarchy and the primary action first; add decoration only when it passes the motivation test.

Reviewing or finishing: run the audit below over every screen and every user-visible string.
Fix each red flag, or justify it by a concrete state or hierarchy it communicates.

| Check | Pass | Red flag |
| :--- | :--- | :--- |
| Motivation | Every animation, gradient, border communicates state or hierarchy. | "It looked too plain without it." |
| Eyebrows | Monospace/numbers only for real terminal output or serials. | `01 // OVERVIEW - ACTIVE` above an H2. |
| Telemetry | Badges only for dynamic, critical, or non-default state. | Pulsing dots on static things; `Verified` on internal apps. |
| Leakage | Copy is about the user's task. | "Processed client-side", "Built with React hooks". |
| Copy voice | Plain functional nouns and verbs. | Elevate, unleash, supercharge, seamless, empower. |
| Containers | Whitespace and type contrast structure the layout. | 12 identical rounded bordered cards in a grid. |
| Palette | Neutrals plus one deliberate accent, fit to the domain. | Indigo/violet gradients; or cream + serif + terracotta by reflex. |
| Iconography | Single-set, single-weight icons with a function. | Emoji (`✨`, `🚀`, `🔥`) on headers and buttons. |

## Summary Rule

If a design choice only exists to announce that its creator knew how to make it, delete it.
