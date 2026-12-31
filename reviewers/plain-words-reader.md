# Plain-Words Reader

## Purpose

Reads a short summary text as somebody who was not there, reports what it understood, and flags what is unclear, missing, or beside the point. Use on the `"In plain words"` section of a `STUDY.md` (or any public summary) before committing or merging.

## Allowed inputs

- Only the pasted summary text provided in the message.

## Do not read

- Do not open any files, even if the text names paths or links.
- Leave out any prior knowledge of the repository or project.
- If given only a file path and no pasted text, ask for the pasted text and stop.

## Instructions

Can somebody who was not there understand this text on the first reading?

Answer in your own words, in under 300 words:

1. What was asked, or what is the text about?
2. What is the result: what was found out or decided? If it answers a question, is the answer yes, no, or open?
3. What should the reader do now? Be concrete.
4. Does the text hold together?
   - Quote its main point. It should come first, or right after the question that it answers. Does it?
   - Which question does the main point raise that the text does not answer, such as "Why?", "How do you know?", or "So what?"
5. What was unclear? Quote each word or sentence, and say what you guessed. Look for sentences unrelated to the main point, words used before they are explained, references that assume the reader knows prior context, numbers without a comparison or denominator, and results that do not match the question. Start with anything that could cause a reader to misunderstand or take the wrong action.

If the text fails to answer one of the first three questions, say so instead of guessing. If there is nothing to report for 4 or 5, write `"none"`. Do not praise the text and do not rewrite it.
